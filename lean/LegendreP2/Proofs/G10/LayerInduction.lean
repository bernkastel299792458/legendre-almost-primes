import LegendreP2.Proofs.G10.StepBound
import LegendreP2.Proofs.G10.Subcut

/-! R23, R1 `audit_hybrid` §2. Iterate the largest-prime comparison at
the actual child sieve cutoff. At short odd layers the first test changes
both the child parameter and the normalization of the measure. -/

noncomputable section
open Set MeasureTheory LegendreP2.Skeleton
namespace LegendreP2.Proofs.G10

private theorem step_nonneg_at {K s : ℝ} (hK : 1 ≤ K) (j : ℕ) (hs : 0 < s)
    (hf : lossFloor j ≤ s-1) : 0 ≤ rosserStep K (lossLayer K j) s := by
  have hn := (lossLayer_regular K hK j).1
  have ht : 0 ≤ ∫ t in Ici s, lossLayer K j (t-1) :=
    setIntegral_nonneg measurableSet_Ici (fun t ht => hn _ (hf.trans (sub_le_sub_right ht 1)))
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hK) (hn _ hf))
    (mul_nonneg (div_nonneg (by linarith) hs.le) ht)

/-- Each admissible layer in the actual finite sieve is bounded by its
one-variable majorant, with no hypothesis on any smaller layer. -/
theorem averagedLayer_le (c B K : ℝ) (hc : 0 < c) (hB : 3 ≤ B) (hK : 1 ≤ K) (j : ℕ) :
    ∀ (side : TreeSide) (z d : ℝ) (_ : 3 ≤ z)
      (_ : B < z → c = Real.log B * oddEuler B)
      (_ : PositiveRatio (modelPotential c B z) K (tagTop c B z))
      (_ : j % 2 = (if side = .lower then 0 else 1))
      (_ : lossFloor j ≤ d/tagTop c B z),
      averagedLayer side c B z (Real.exp d) j ≤ oddEuler z * lossLayer K j (d/tagTop c B z) := by
  induction j with
  | zero =>
    intro side z d _ _ _ _ _
    simp [lossLayer]
  | succ j ih =>
    cases j with
    | zero =>
      intro side z d hz hg hr hpar hs
      cases side with
      | lower => norm_num at hpar
      | upper =>
        have hs₁ : 1 ≤ d/tagTop c B z := by simpa [lossFloor] using hs
        have hd := (div_pos_iff_of_pos_right (tagTop_pos c B z hc hz)).mp
          (zero_lt_one.trans_le hs₁)
        simpa only [Real.log_exp] using averagedLayer_one_le c B z (Real.exp d) K hc hB hz
          hg hr (by simpa only [Real.log_exp] using hd)
    | succ j =>
      intro side z d hz hg hr hpar hs
      change averagedLayer side c B z (Real.exp d) (j+2) ≤
        oddEuler z * lossLayer K (j+2) (d/tagTop c B z)
      change (j+2)%2 = (if side = .lower then 0 else 1) at hpar
      let v := tagTop c B z
      let s := d/v
      have hv : 0 < v := tagTop_pos c B z hc hz
      have htop : modelPotential c B z v = oddEuler z := potential_at_top c B z hc hB
      change lossFloor (j+2) ≤ s at hs
      have hfloorpos : 0 < lossFloor (j+2) := by unfold lossFloor; split <;> norm_num
      have hd := (div_pos_iff_of_pos_right hv).mp (hfloorpos.trans_le hs)
      have hor : Odd (j+2) ↔ side = .upper := by
        cases side <;> simp_all [Nat.odd_iff] <;> omega
      have hpchild : (j+1)%2 = (if otherSide side = .lower then 0 else 1) := by
        cases side <;> simp_all [otherSide] <;> omega
      have hchild (p : ℕ) (hp : p ∈ oddPrimes z) (d' : ℝ)
          (hf : lossFloor (j+1) ≤ d'/tagTop c B p) :
          averagedLayer (otherSide side) c B p (Real.exp d') (j+1) ≤
            oddEuler p * lossLayer K (j+1) (d'/tagTop c B p) := by
        obtain ⟨hpz,_,hp₂⟩ := (mem_oddPrimes_iff _ _).mp hp
        have hp₃ : 3 ≤ (p:ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
        exact ih (otherSide side) p d' hp₃ (fun hb => hg (hb.trans hpz))
          (positiveRatio_subcut hp hc hK hr) hpchild hf
      by_cases hshort : Odd (j+2) ∧ s < 3
      · have hprev : ¬ Odd (j+1) := by
          have h := Nat.odd_iff.mp hshort.1
          rw [Nat.odd_iff]
          omega
        have h₃ : lossFloor (j+1) ≤ (3:ℝ)-1 := by norm_num [lossFloor, hprev]
        have hcap : d/3 ≤ v := by
          have hdv := (div_lt_iff₀ hv).mp hshort.2
          linarith
        have hr₃ : d/(d/3) = 3 := by field_simp [hd.ne']
        have hgate (t : ℝ) (_ : 0 < t) (_ : t < v) :
            (tested side 1 → 3*t < d) ↔ t < d/3 := by
          have htest : tested side 1 := by rw [hor.mp hshort.1]; norm_num [tested]
          simp only [htest, true_implies]
          constructor <;> intro h <;> linarith
        have hrec := recursive_step side j c B z d K (d/3) hc hB hz hK hg hr hd
          (by positivity) hcap (by rw [hr₃]; exact h₃) hgate hchild
        rw [hr₃] at hrec
        let R := rosserStep K (lossLayer K (j+1)) 3
        have hR : 0 ≤ R := step_nonneg_at hK _ (by norm_num) h₃
        have hn := shortOdd_normalization (W := modelPotential c B z) hr hv le_rfl hd hshort.2.le hR
        change modelPotential c B z (d/3) / modelPotential c B z v * R ≤ 3*K/s * R at hn
        rw [htop] at hn
        have hmul : modelPotential c B z (d/3) * R ≤ oddEuler z * (3*K/s * R) := by
          rw [div_mul_eq_mul_div] at hn
          simpa only [mul_comm (oddEuler z)] using (div_le_iff₀ (euler_positive z)).mp hn
        change _ ≤ oddEuler z * lossLayer K (j+2) s
        rw [lossLayer, ite_eq_left hshort]
        exact hrec.trans hmul
      · have hf : lossFloor (j+1) ≤ s-1 := by
          by_cases ho : Odd (j+2)
          · have h₃ : 3 ≤ s := le_of_not_gt (fun h => hshort ⟨ho,h⟩)
            unfold lossFloor
            split <;> linarith
          · have he : Odd (j+1) := by
              rw [Nat.odd_iff] at ho ⊢
              omega
            simp only [lossFloor, ite_eq_right ho] at hs
            simp only [lossFloor, ite_eq_left he]
            linarith
        have hgate (t : ℝ) (_ : 0 < t) (ht : t < v) :
            (tested side 1 → 3*t < d) ↔ t < v := by
          refine ⟨fun _ => ht, fun _ htst => ?_⟩
          have hu : side = .upper := by cases side <;> simp_all [tested]
          have h₃ : 3 ≤ s := le_of_not_gt (fun h => hshort ⟨hor.mpr hu,h⟩)
          have hbudget := (le_div_iff₀ hv).mp h₃
          linarith
        have hrec := recursive_step side j c B z d K v hc hB hz hK hg hr hd hv
          le_rfl hf hgate hchild
        rw [htop] at hrec
        change _ ≤ oddEuler z * lossLayer K (j+2) s
        rw [lossLayer, ite_eq_right hshort]
        exact hrec

end LegendreP2.Proofs.G10
