import LegendreP2.Proofs.G11.Contraction

/-! # R4. Truncation after the 64th Rosser layer

R1 `audit_rosser_envelope`, “定点格和整个无穷尾”, and S1 `KERNELS`.
The two parity domains are tracked at each recursion. Summing in consecutive
pairs charges exactly one layer per side, up to any finite truncation.
-/

noncomputable section
open Finset MeasureTheory LegendreP2.Skeleton
namespace LegendreP2.Proofs.G11

private def layerStart (n : ℕ) : ℝ := if Odd n then 1 else 2

private lemma layerStart_le_two (n : ℕ) : layerStart n ≤ 2 := by
  unfold layerStart
  split <;> norm_num

private lemma direct_domain {n : ℕ} {s : ℝ} (hs : layerStart (n+2) ≤ s)
    (hd : ¬ (Odd (n+2) ∧ s < 3)) : 2 ≤ s ∧ layerStart (n+1) ≤ s-1 := by
  by_cases ho : Odd (n+2)
  · have h3 : 3 ≤ s := le_of_not_gt (fun h => hd ⟨ho, h⟩)
    constructor <;> linarith [layerStart_le_two (n+1)]
  · have ho' : Odd (n+1) := by
      rw [Nat.odd_iff] at *
      omega
    simp [layerStart, ho] at hs
    simp [layerStart, ho']
    exact ⟨hs, by linarith⟩

private lemma step_nonneg {K s : ℝ} {b : ℝ → ℝ} (hK : 1 ≤ K) (hs : 2 ≤ s)
    (hb : ∀ u : ℝ, s-1 ≤ u → 0 ≤ b u) : 0 ≤ rosserStep K b s := by
  unfold rosserStep
  have hi : 0 ≤ ∫ y in Set.Ici s, b (y-1) :=
    setIntegral_nonneg measurableSet_Ici (fun _ hy => hb _ (sub_le_sub_right hy _))
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hK) (hb _ le_rfl))
    (mul_nonneg (div_nonneg (by linarith) (by linarith)) hi)

private lemma layer_nonneg {K : ℝ} (hK : 1 ≤ K) (n : ℕ) :
    ∀ s : ℝ, layerStart n ≤ s → 0 ≤ lossLayer K n s := by
  induction n with
  | zero => simp [lossLayer]
  | succ n ih =>
    intro s hs
    cases n with
    | zero =>
      have hs1 : 1 ≤ s := by simpa [layerStart] using hs
      simp only [lossLayer]
      split_ifs with h
      · have hpos : 0 < s := by linarith
        have : 1 ≤ 3*K/s := (le_div_iff₀ hpos).2 (by linarith)
        linarith
      · rfl
    | succ n =>
      change 0 ≤ lossLayer K (n+2) s
      rw [lossLayer]
      split_ifs with h
      · have hs1 : 1 ≤ s := by simpa [layerStart, h.1] using hs
        have hb : ∀ u : ℝ, 3-1 ≤ u → 0 ≤ lossLayer K (n+1) u := by
          intro u hu
          apply ih
          linarith [layerStart_le_two (n+1)]
        exact mul_nonneg (div_nonneg (by linarith) (by linarith))
          (step_nonneg hK (by norm_num) hb)
      · obtain ⟨h2, hprev⟩ := direct_domain hs h
        exact step_nonneg hK h2 (fun u hu => ih u (hprev.trans hu))

private lemma selected_domain {side : TreeSide} {s : ℝ} {n : ℕ}
    (hs : (if side = .lower then 2 else 1 : ℝ) ≤ s)
    (hn : n % 2 = (if side = .lower then 0 else 1)) : layerStart n ≤ s := by
  cases side <;> simp_all [layerStart, Nat.odd_iff]

private lemma sum_mono {side : TreeSide} {K s : ℝ} (hK : 1 ≤ K)
    (hs : (if side = .lower then 2 else 1 : ℝ) ≤ s) :
    Monotone (layerSum side K s) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [layerSum, Finset.sum_range_succ, le_add_iff_nonneg_right]
  by_cases h : (n+1) % 2 = (if side = .lower then 0 else 1)
  · rw [ite_eq_left h]
    exact layer_nonneg hK _ _ (selected_domain hs h)
  · rw [ite_eq_right h]

private lemma weight_nonneg (s : ℝ) : 0 ≤ rosserH s := by
  unfold rosserH
  split_ifs with h₂ h₃
  · exact (Real.exp_pos _).le
  · exact (Real.exp_pos _).le
  · exact div_nonneg (by positivity) (by linarith)

private lemma layer_geometric {K N : ℝ} (hK : 1 ≤ K ∧ K ≤ 1.00027) (hN : 0 ≤ N)
    (h64 : ∀ u : ℝ, 2 ≤ u → lossLayer K 64 u ≤ N * rosserH u) (m : ℕ) :
    ∀ s : ℝ, layerStart (64+m) ≤ s →
      lossLayer K (64+m) s ≤ (N * (0.99:ℝ)^m) * rosserH s := by
  induction m with
  | zero =>
    simpa [layerStart, Nat.odd_iff] using h64
  | succ m ih =>
    intro s hs
    have heq : 64+(m+1) = (63+m)+2 := by omega
    rw [heq] at hs ⊢
    rw [lossLayer]
    have heq' : 63+m+1 = 64+m := by omega
    rw [heq', pow_succ, ← mul_assoc]
    have hb (u : ℝ) (hu : layerStart (64+m) ≤ u) :=
      And.intro (layer_nonneg hK.1 _ _ hu) (ih u hu)
    split_ifs with h
    · apply short_contract <;> try assumption
      · positivity
      · simpa [layerStart, h.1] using hs
      · exact h.2
      · exact fun u hu => hb u ((layerStart_le_two _).trans hu)
    · obtain ⟨h2, hprev⟩ := direct_domain hs h
      rw [heq'] at hprev
      exact step_contract _ _ _ _ hK (by positivity) h2 (fun u hu => hb u (hprev.trans hu))

private lemma sum_succ (side : TreeSide) (K s : ℝ) (n : ℕ) :
    layerSum side K s (n+1) = layerSum side K s n +
      if (n+1) % 2 = (if side = .lower then 0 else 1)
      then lossLayer K (n+1) s else 0 := by
  simp only [layerSum, Finset.sum_range_succ]

theorem envelope_tail (side : TreeSide) (K s N : ℝ) (j : ℕ)
    (hK : 1 ≤ K ∧ K ≤ 1.00027) (hs : (if side = .lower then 2 else 1 : ℝ) ≤ s) (hN : 0 ≤ N)
    (h64 : ∀ u : ℝ, 2 ≤ u → lossLayer K 64 u ≤ N * rosserH u) :
    layerSum side K s j ≤ layerSum side K s 64 +
      N * rosserH s * (if side = .lower then (0.99:ℝ)^2 else 0.99)/(1-0.99^2) := by
  have hbound := layer_geometric hK hN h64
  have hpair (k : ℕ) :
      layerSum side K s (64+2*k+2) ≤ layerSum side K s (64+2*k) +
        (N * rosserH s * (if side = .lower then (0.99:ℝ)^2 else 0.99)) * ((0.99:ℝ)^2)^k := by
    rw [show 64+2*k+2 = (64+2*k+1)+1 by omega, sum_succ, sum_succ]
    have hodd : (64+2*k+1) % 2 = 1 := by omega
    have heven : (64+2*k+1+1) % 2 = 0 := by omega
    cases side with
    | lower =>
      simp only [hodd, heven, ite_true, ite_false, Nat.one_ne_zero, add_zero]
      apply add_le_add_right
      have hl := hbound (2*k+2) s (by
        apply (layerStart_le_two _).trans
        simpa using hs)
      rw [show 64+(2*k+2) = 64+2*k+1+1 by omega, pow_add, pow_mul] at hl
      linarith only [hl]
    | upper =>
      simp only [hodd, heven, reduceCtorEq, ite_false, ite_true, Nat.zero_ne_one, add_zero]
      apply add_le_add_right
      have hl := hbound (2*k+1) s (by
        simpa [layerStart, Nat.odd_iff, show (64+(2*k+1)) % 2 = 1 by omega] using hs)
      rw [show 64+(2*k+1) = 64+2*k+1 by omega, pow_succ, pow_mul] at hl
      linarith only [hl]
  let T := N * rosserH s * (if side = .lower then (0.99:ℝ)^2 else 0.99) / (1-0.99^2)
  have hT : 0 ≤ T := by
    dsimp [T]
    have hH := weight_nonneg s
    split_ifs <;> positivity
  have ht (k : ℕ) : layerSum side K s (64+2*k) + T * ((0.99:ℝ)^2)^k ≤
      layerSum side K s 64 + T := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 64+2*(k+1) = 64+2*k+2 by omega, pow_succ]
      apply le_trans (add_le_add_left (hpair k) _)
      convert ih using 1
      dsimp [T]
      ring
  calc
    layerSum side K s j ≤ layerSum side K s (64+2*j) :=
      sum_mono hK.1 hs (by omega)
    _ ≤ layerSum side K s (64+2*j) + T * ((0.99:ℝ)^2)^j :=
      le_add_of_nonneg_right (mul_nonneg hT (by positivity))
    _ ≤ _ := ht j

end LegendreP2.Proofs.G11
