import LegendreP2.Proofs.G19.HalfBand
import LegendreP2.Proofs.G19.Bands

/-! Reduction of either side of an integer resonance to the one-sided
summation-by-parts bound of S2/TYPE_II.md §1. -/
namespace LegendreP2.Proofs.G19
noncomputable section
open LegendreP2.Skeleton
open scoped ComplexConjugate

theorem phase_add (x y : ℝ) : fourierE (x+y) = fourierE x * fourierE y := by
  unfold fourierE
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem phase_nat (j : ℕ) : fourierE j = 1 := by
  unfold fourierE
  convert Complex.exp_nat_mul_two_pi_mul_I j using 2
  push_cast
  ring

private theorem phase_sub_nat (x : ℝ) (j : ℕ) : fourierE (x-j) = fourierE x := by
  conv_rhs => rw [← sub_add_cancel x (j : ℝ), phase_add, phase_nat, mul_one]

private theorem phase_neg (x : ℝ) : fourierE (-x) = conj (fourierE x) := by
  simp only [fourierE, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    mul_neg, Complex.ofReal_neg, neg_mul]

private theorem consecutive_eq_Ico (T : Finset ℕ) (hn : T.Nonempty)
    (hT : ∀ i ∈ T, ∀ k ∈ T, ∀ n : ℕ, i ≤ n → n ≤ k → n ∈ T) :
    T = Finset.Ico (T.min' hn) (T.max' hn + 1) := by
  ext n
  rw [Finset.mem_Ico, Nat.lt_succ_iff]
  exact ⟨fun h => ⟨T.min'_le _ h, T.le_max' _ h⟩,
    fun h => hT _ (T.min'_mem hn) _ (T.max'_mem hn) n h.1 h.2⟩

theorem phase_half_strips (s : Finset ℕ) (z : ℕ → ℂ) (t : ℕ → ℝ)
    (hz : ∀ n, ‖z n‖ = 1)
    (hstep : ∀ n ∈ s, z (n+1) = z n * fourierE (t n))
    (hm : AntitoneOn t (s : Set ℕ)) : HalfStripEstimate s z t := by
  classical
  intro T j η hη hs hT hside
  rcases T.eq_empty_or_nonempty with he | hn
  · subst T
    simp only [Finset.sum_empty, norm_zero]
    positivity
  let p := T.min' hn
  let q := T.max' hn + 1
  have hI : T = Finset.Ico p q := consecutive_eq_Ico T hn hT
  rw [hI] at hs hside ⊢
  have hm' : AntitoneOn t (Set.Ico p q) := by
    intro i hi k hk hik
    exact hm (hs (Finset.mem_Ico.mpr hi)) (hs (Finset.mem_Ico.mpr hk)) hik
  rcases hside with right | left
  · apply halfBand_bound z (fun n => t n-j) p q η hη hz
    · intro n hn'
      rw [phase_sub_nat, hstep n (hs hn')]
    · exact Or.inl (fun i hi k hk hik => sub_le_sub_right (hm' hi hk hik) _)
    · exact right
  · have h := halfBand_bound (fun n => conj (z n)) (fun n => (j : ℝ)-t n) p q η hη
        (fun n => (Complex.norm_conj _).trans (hz n)) (by
          intro n hn'
          rw [hstep n (hs hn'), map_mul, ← phase_neg]
          congr 1
          rw [show (j:ℝ)-t n = -(t n-j) by ring, phase_neg, phase_neg, phase_sub_nat])
        (Or.inr (fun i hi k hk hik => sub_le_sub_left (hm' hi hk hik) _)) left
    simpa only [← map_sum, Complex.norm_conj] using h

end
end LegendreP2.Proofs.G19
