import LegendreP2.Skeleton.Oscillation

/-! Reindex the right-closed odd axis of S2/PRIME.md P1 and sum its
zero and positive frequencies using the two analytic inputs. -/
namespace LegendreP2.Proofs.G18

open LegendreP2.Skeleton
open scoped BigOperators ComplexConjugate

private lemma oddAxis_mem_iff {U : ℝ} (hU : 0 ≤ U) (n : ℕ) :
    n ∈ oddAxis U ↔ U/2 < n ∧ (n : ℝ) ≤ U ∧ Odd n := by
  simp only [oddAxis, fullAxis, Finset.mem_filter, Finset.mem_Ioc, Nat.floor_lt
    (show 0 ≤ U/2 by positivity), Nat.le_floor_iff hU, and_assoc]

private lemma oddAxis_sum_eq (U : ℝ) (hU : 2 ≤ U) (F : ℝ → ℂ) :
    ∑ u ∈ oddAxis U, F u =
    ∑ j ∈ Finset.Ioc ⌊(U/2-1)/2⌋ ⌊(U-1)/2⌋, F (2*(j : ℝ)+1) := by
  classical
  have hU₀ : 0 ≤ U := by linarith
  symm
  apply Finset.sum_bij (fun (j : ℤ) _ => (2*j+1).toNat)
  · intro j hj
    obtain ⟨hl,hr⟩ := Finset.mem_Ioc.mp hj
    have hl' := Int.floor_lt.mp hl
    have hr' := Int.le_floor.mp hr
    have hj₀ : 0 ≤ j := by exact_mod_cast (show (0 : ℝ) ≤ j by linarith)
    have hc : ((2*j+1).toNat : ℝ) = 2*(j:ℝ)+1 := by
      rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (by omega : 0 ≤ 2*j+1)]
      push_cast
      rfl
    rw [oddAxis_mem_iff hU₀, hc]
    refine ⟨by linarith, by linarith, j.toNat, ?_⟩
    omega
  · intro j hj k hk h
    have hj' := Int.floor_lt.mp (Finset.mem_Ioc.mp hj).1
    have hk' := Int.floor_lt.mp (Finset.mem_Ioc.mp hk).1
    have hj₀ : 0 ≤ j := by exact_mod_cast (show (0 : ℝ) ≤ j by linarith)
    have hk₀ : 0 ≤ k := by exact_mod_cast (show (0 : ℝ) ≤ k by linarith)
    omega
  · intro n hn
    obtain ⟨hl,hr,d,hd⟩ := (oddAxis_mem_iff hU₀ n).mp hn
    refine ⟨(d : ℤ), Finset.mem_Ioc.mpr ⟨Int.floor_lt.mpr ?_, Int.le_floor.mpr ?_⟩, ?_⟩
    all_goals subst n <;> push_cast at * <;> first | linarith | omega
  · intro j hj
    have hl := Int.floor_lt.mp (Finset.mem_Ioc.mp hj).1
    have hj₀ : 0 ≤ 2*j+1 := by exact_mod_cast (show (0 : ℝ) ≤ 2*(j : ℝ)+1 by linarith)
    congr 1
    rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg hj₀]
    push_cast
    ring

private lemma nonzero_band_card (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    (((freqBand α β).erase 0).card : ℝ) ≤ 2*β := by
  classical
  let s := (freqBand α β).erase 0
  by_cases he : s.Nonempty
  · obtain ⟨k, hk⟩ := he
    have upper : ∀ j ∈ s, (j:ℝ) < β+1/2 := by
      intro j hj
      have hm := (Finset.mem_Icc.mp (Finset.mem_erase.mp hj).2).2
      exact Int.lt_ceil.mp (by omega)
    have lower : ∀ j ∈ s, 1 ≤ j := by
      intro j hj
      have hm := (Finset.mem_Icc.mp (Finset.mem_erase.mp hj).2).1
      have hh : α - 1/2 < (j:ℝ) := Int.floor_lt.mp (by omega)
      have hjn := (Finset.mem_erase.mp hj).1
      have hj0 : (-1 : ℤ) < j := by exact_mod_cast (show (-1:ℝ) < j by linarith)
      omega
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast lower k hk
    have hb' := upper k hk
    have ss : s ⊆ Finset.Icc (1 : ℤ) ⌊2*β⌋ := by
      intro j hj
      exact Finset.mem_Icc.mpr ⟨lower j hj, Int.le_floor.mpr (by linarith [upper j hj])⟩
    have hf : (0 : ℤ) ≤ ⌊2*β⌋ := Int.floor_nonneg.mpr (by positivity)
    have hc := Finset.card_le_card ss
    rw [Int.card_Icc] at hc
    have hce : (s.card : ℤ) ≤ ⌊2*β⌋ := by omega
    exact (show (s.card : ℝ) ≤ (⌊2*β⌋ : ℤ) by exact_mod_cast hce).trans (Int.floor_le _)
  · change (s.card : ℝ) ≤ 2*β
    rw [Finset.not_nonempty_iff_eq_empty.mp he]
    simp
    positivity

theorem oddAxis_fourier_bound (hp : oddPoisson) (hs : oddStationary)
    (U G : ℝ) (hU : 2 ≤ U) (hG : 0 < G) :
    ‖∑ u ∈ oddAxis U, fourierE (-G/u)‖ ≤
      (4+3/Real.pi*Real.log (2+6*G/U^2)) + U^2/(2*Real.pi*G) +
      16*Real.sqrt (2/Real.pi)*Real.sqrt (G/U) := by
  classical
  let a := (U/2-1)/2
  let b := (U-1)/2
  let s := freqBand (2*G/U^2) (8*G/U^2)
  let f := oddIntegral G a b
  have hUp : 0 < U := by linarith
  have hstat := hs U G hU hG
  change ‖f 0‖ ≤ _ ∧ ∀ k, ‖f k‖ ≤ _ at hstat
  have hcount := nonzero_band_card (2*G/U^2) (8*G/U^2) (by positivity) (by positivity)
  change ((s.erase 0).card : ℝ) ≤ _ at hcount
  let C := 4 / Real.sqrt (Real.pi*(8*G/U^3))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hb : ‖∑ k ∈ s, f k‖ ≤ U^2/(2*Real.pi*G) + (2*(8*G/U^2))*C := by
    have hn : ‖∑ k ∈ s.erase 0, f k‖ ≤ (2*(8*G/U^2))*C := calc
      _ ≤ ∑ _k ∈ s.erase 0, C := norm_sum_le_of_le _ (fun k _ => hstat.2 k)
      _ = ((s.erase 0).card : ℝ)*C := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcount hC
    by_cases hz : 0 ∈ s
    · rw [← Finset.sum_erase_add s f hz]
      linarith [norm_add_le (∑ k ∈ s.erase 0, f k) (f 0), hstat.1]
    · rw [Finset.erase_eq_of_notMem hz] at hn
      have hzero : 0 ≤ U^2/(2*Real.pi*G) := by positivity
      linarith
  have hcoef : 2*(8*G/U^2)*C = 16*Real.sqrt (2/Real.pi)*Real.sqrt (G/U) := by
    dsimp [C]
    rw [mul_assoc (16 : ℝ), ← Real.sqrt_mul (by positivity : 0 ≤ 2/Real.pi)]
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    simp only [mul_pow, div_pow, Real.sq_sqrt (by positivity : 0 ≤ Real.pi*(8*G/U^3)),
      Real.sq_sqrt (by positivity : 0 ≤ 2/Real.pi*(G/U))]
    field_simp
    <;> ring
  rw [hcoef] at hb
  rw [oddAxis_sum_eq U hU (fun u => fourierE (-G/u))]
  have hP := hp U G hU hG
  change ‖_ - ∑ k ∈ s, f k‖ ≤ _ at hP
  rw [show 8*G/U^2-2*G/U^2+2 = 2+6*G/U^2 by ring] at hP
  linarith [norm_sub_norm_le
    (∑ j ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, fourierE (-G/(2*(j:ℝ)+1))) (∑ k ∈ s, f k)]

end LegendreP2.Proofs.G18
