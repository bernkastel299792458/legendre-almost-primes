import LegendreP2.Proofs.G16.PhaseAverage
/-! F2c, S8 PHASE8 §2. Finite endpoint and stationary point tests for the
periodic sum of sawteeth and its piecewise quadratic primitive. -/
noncomputable section
open Finset LegendreP2.Skeleton
namespace LegendreP2.Proofs.G16

private def saw (M : ℕ) (a : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ d ∈ M.divisors, a d * (Int.fract (t/d) - 1/2)

private lemma reduce_cell (M : ℕ) (hM : 0 < M) (t : ℝ) :
    ∃ i : ℕ, i < M ∧ ∃ s : ℝ, 0 ≤ s ∧ s < 1 ∧
      ∀ d ∈ M.divisors, Int.fract (t/d) = Int.fract (((i:ℝ)+s)/d) := by
  let y := Int.fract (t / M) * M
  have hy : y ∈ Set.Ico 0 (M:ℝ) := Int.fract_div_mul_self_mem_Ico _ _ (by exact_mod_cast hM)
  let i := ⌊y⌋₊
  have hi : (i:ℝ) ≤ y := Nat.floor_le hy.1
  have hi' : y < (i:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨i, by exact_mod_cast hi.trans_lt hy.2, y-i, by linarith, by linarith, ?_⟩
  intro d hd
  obtain ⟨e, he⟩ := Nat.dvd_of_mem_divisors hd
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  have he' : (M:ℝ) = d * e := by exact_mod_cast he
  have hperiod := Int.fract_div_mul_self_add_zsmul_eq (M:ℝ) t (by exact_mod_cast hM.ne')
  change y + _ = t at hperiod
  rw [zsmul_eq_mul] at hperiod
  apply Int.fract_eq_fract.2
  refine ⟨⌊t / (M:ℝ)⌋ * (e:ℤ), ?_⟩
  push_cast
  rw [← sub_div, div_eq_iff hd']
  linear_combination -hperiod + (⌊t / (M:ℝ)⌋ : ℝ) * he'

private lemma fract_cell (i d : ℕ) (hd : 0 < d) (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    let v := Int.fract ((i:ℝ)/d) + s/d
    0 ≤ v ∧ v ≤ 1 ∧ (s < 1 → v < 1) ∧ Int.fract (((i:ℝ)+s)/d) = Int.fract v := by
  dsimp only
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hrem : ((i%d:ℕ):ℝ)+1 ≤ d := by exact_mod_cast Nat.mod_lt i hd
  refine ⟨by positivity [Int.fract_nonneg ((i:ℝ)/d)], ?_, ?_, ?_⟩
  · rw [Int.fract_div_natCast_eq_div_natCast_mod, ← add_div, div_le_one hd']
    linarith
  · intro h
    rw [Int.fract_div_natCast_eq_div_natCast_mod, ← add_div, div_lt_one hd']
    linarith
  · rw [add_div, Int.fract_fract_add]

private lemma saw_cell (M : ℕ) (a : ℕ → ℝ) (i : ℕ) (s : ℝ)
    (hs : 0 ≤ s) (hs' : s < 1) :
    saw M a (i+s) = phaseEdge M a i false + (∑ d ∈ M.divisors, a d/d)*s := by
  unfold saw phaseEdge
  rw [sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  obtain ⟨h0, _, hlt, hfract⟩ := fract_cell i d (Nat.pos_of_mem_divisors hd) s hs hs'.le
  rw [hfract, Int.fract_eq_self.2 ⟨h0, hlt hs'⟩]
  simp
  ring

private lemma edge_next (M : ℕ) (a : ℕ → ℝ) (i : ℕ) :
    phaseEdge M a (i+1) true = phaseEdge M a i false + ∑ d ∈ M.divisors, a d/d := by
  unfold phaseEdge
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  have hd' := Nat.pos_of_mem_divisors hd
  have hdR : (0:ℝ) < d := by exact_mod_cast hd'
  obtain ⟨h0, h1, _, hf⟩ := fract_cell i d hd' 1 zero_le_one le_rfl
  have hpos : 0 < Int.fract ((i:ℝ)/d) + 1/d :=
    add_pos_of_nonneg_of_pos (Int.fract_nonneg _) (by positivity)
  have heq : Int.fract (((i+1:ℕ):ℝ) / d) = 0 ↔ d ∣ i+1 := by
    rw [Int.fract_div_natCast_eq_div_natCast_mod, div_eq_zero_iff, or_iff_left hdR.ne',
      Nat.cast_eq_zero, Nat.dvd_iff_mod_eq_zero]
  push_cast at heq ⊢
  by_cases h : Int.fract ((i:ℝ)/d) + 1/d = 1
  · rw [h] at hf
    simp only [Int.fract_one] at hf
    simp [hf, heq.mp hf]
    linear_combination -(a d) * h
  · rw [Int.fract_eq_self.2 ⟨h0, lt_of_le_of_ne h1 h⟩] at hf
    have hnd := mt heq.mpr (ne_of_gt (hf ▸ hpos))
    simp [hnd, hf]
    ring

private lemma primitive_cell (M : ℕ) (a : ℕ → ℝ) (i : ℕ) (s : ℝ)
    (hs : 0 ≤ s) (hs' : s ≤ 1) :
    phasePrimitive M a (i+s) = phasePrimitive M a i +
      phaseEdge M a i false * s + (∑ d ∈ M.divisors, a d/d)*s^2/2 := by
  unfold phasePrimitive phaseEdge
  rw [sum_mul, sum_mul, sum_div, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  have hd' := Nat.pos_of_mem_divisors hd
  have hdR : (d:ℝ) ≠ 0 := by exact_mod_cast hd'.ne'
  obtain ⟨h0, h1, _, hf⟩ := fract_cell i d hd' s hs hs'
  let v := Int.fract ((i:ℝ)/d) + s/d
  have hquad : (Int.fract v)^2 - Int.fract v = v^2 - v := by
    rcases lt_or_eq_of_le h1 with h | h
    · rw [Int.fract_eq_self.2 ⟨h0, h⟩]
    · change v = 1 at h
      simp [h]
  rw [hf, hquad]
  simp [v]
  field_simp
  ring

/-- A quadratic on a closed unit cell attains an upper bound among the
endpoints and the projected stationary point. This includes zero slope. -/
private lemma quad_upper (A B C s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    let Q := fun u : ℝ => A+B*u+C*u^2/2
    Q s ≤ Q 0 ∨ Q s ≤ Q 1 ∨ Q s ≤ Q (min 1 (max 0 (-B/C))) := by
  dsimp only
  by_cases hc : 0 ≤ C
  · have hw := mul_nonneg hc (mul_nonneg hs (sub_nonneg.mpr hs'))
    by_cases hb : 0 ≤ B+C/2
    · right; left
      nlinarith only [hw, mul_nonneg (sub_nonneg.mpr hs') hb]
    · left
      nlinarith only [hw, mul_nonpos_of_nonneg_of_nonpos hs (le_of_not_ge hb)]
  · have hc' : C < 0 := lt_of_not_ge hc
    let r := -B/C
    have hr : r*C = -B := div_mul_cancel₀ _ hc'.ne
    change _ ∨ _ ∨ _ ≤ A + B*(min 1 (max 0 r)) + C*(min 1 (max 0 r))^2/2
    by_cases h : r ≤ 0
    · left
      have hb : B ≤ 0 := by linarith [mul_nonneg_of_nonpos_of_nonpos h hc'.le]
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos hs hb, mul_nonpos_of_nonpos_of_nonneg hc'.le (sq_nonneg s)]
    · by_cases h' : 1 ≤ r
      · right; left
        have hb : 0 ≤ B+C := by nlinarith only [hr, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h') hc'.le]
        nlinarith only [mul_nonneg hb (sub_nonneg.mpr hs'),
          mul_nonpos_of_nonpos_of_nonneg hc'.le (sq_nonneg (1-s))]
      · right; right
        rw [max_eq_right (le_of_lt (lt_of_not_ge h)), min_eq_right (le_of_lt (lt_of_not_ge h'))]
        nlinarith only [mul_nonpos_of_nonpos_of_nonneg hc'.le (sq_nonneg (r-s)),
          congrArg (· * r) hr, congrArg (· * s) hr]

private lemma quad_lower (A B C s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    let Q := fun u : ℝ => A+B*u+C*u^2/2
    Q 0 ≤ Q s ∨ Q 1 ≤ Q s ∨ Q (min 1 (max 0 (-B/C))) ≤ Q s := by
  have h := quad_upper (-A) (-B) (-C) s hs hs'
  dsimp only at h ⊢
  simp only [neg_neg, div_neg, neg_div] at h ⊢
  rcases h with h | h | h
  · left; linarith
  · right; left; linarith
  · right; right; linarith

private def samples (M : ℕ) (f : ℕ → Bool → ℝ) (v : ℝ) : Prop :=
  (∃ i ≤ M, ∃ b, f i b ≤ v) ∧ (∃ j ≤ M, ∃ c, v ≤ f j c)

private lemma osc_of_samples {M : ℕ} {f : ℕ → Bool → ℝ} {u v K : ℝ}
    (hu : samples M f u) (hv : samples M f v)
    (hh : ∀ i ≤ M, ∀ j ≤ M, ∀ b c, |f i b - f j c| ≤ K) : |u-v| ≤ K := by
  obtain ⟨⟨i, hi, b, hb⟩, ⟨j, hj, c, hc⟩⟩ := hu
  obtain ⟨⟨k, hk, e, he⟩, ⟨l, hl, g, hg⟩⟩ := hv
  have h1 := (abs_le.mp (hh i hi l hl b g)).1
  have h2 := (abs_le.mp (hh j hj k hk c e)).2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma saw_samples (M : ℕ) (a : ℕ → ℝ) (hM : 0 < M) (t : ℝ) :
    samples M (phaseEdge M a) (saw M a t) := by
  obtain ⟨i, hi, s, hs, hs', hfract⟩ := reduce_cell M hM t
  have he : saw M a t = saw M a (i+s) :=
    sum_congr rfl (fun d hd => by rw [hfract d hd])
  rw [he, saw_cell M a i s hs hs']
  let B := ∑ d ∈ M.divisors, a d/d
  change samples M _ (phaseEdge M a i false + B*s)
  have he' := edge_next M a i
  change _ = _ + B at he'
  by_cases hb : 0 ≤ B
  · exact ⟨⟨i, hi.le, false, by linarith [mul_nonneg hb hs]⟩,
      ⟨i+1, hi, true, by linarith [mul_le_of_le_one_right hb hs'.le]⟩⟩
  · have hb' := le_of_not_ge hb
    exact ⟨⟨i+1, hi, true, by nlinarith only [he', mul_nonpos_of_nonpos_of_nonneg hb' (sub_nonneg.mpr hs'.le)]⟩,
      ⟨i, hi.le, false, by linarith [mul_nonpos_of_nonpos_of_nonneg hb' hs]⟩⟩

private lemma primitive_samples (M : ℕ) (a : ℕ → ℝ) (hM : 0 < M) (t : ℝ) :
    samples M (fun i b => phasePrimitive M a (phaseTest M a i b)) (phasePrimitive M a t) := by
  obtain ⟨i, hi, s, hs, hs', hfract⟩ := reduce_cell M hM t
  have he : phasePrimitive M a t = phasePrimitive M a (i+s) :=
    sum_congr rfl (fun d hd => by rw [hfract d hd])
  let A := phasePrimitive M a i
  let B := phaseEdge M a i false
  let C := ∑ d ∈ M.divisors, a d/d
  let Q := fun u : ℝ => A+B*u+C*u^2/2
  let r := min 1 (max 0 (-B/C))
  have hr0 : 0 ≤ r := le_min zero_le_one (le_max_left _ _)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hc (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) : phasePrimitive M a (i+u) = Q u :=
    primitive_cell M a i u hu hu'
  have h0 : phasePrimitive M a (phaseTest M a i false) = Q 0 := by simp [Q, A, phaseTest]
  have h1 : phasePrimitive M a (phaseTest M a (i+1) false) = Q 1 := by
    simpa [phaseTest] using hc 1 zero_le_one le_rfl
  have hr : phasePrimitive M a (phaseTest M a i true) = Q r := hc r hr0 hr1
  rw [he, hc s hs hs'.le]
  constructor
  · rcases quad_lower A B C s hs hs'.le with h | h | h
    · exact ⟨i, hi.le, false, h0.le.trans h⟩
    · exact ⟨i+1, hi, false, h1.le.trans h⟩
    · exact ⟨i, hi.le, true, hr.le.trans h⟩
  · rcases quad_upper A B C s hs hs'.le with h | h | h
    · exact ⟨i, hi.le, false, h.trans h0.ge⟩
    · exact ⟨i+1, hi, false, h.trans h1.ge⟩
    · exact ⟨i, hi.le, true, h.trans hr.ge⟩

/-- S8 PHASE8 §2. Bound hard and averaged windows by the finite tests
for the combined sawtooth and its primitive. -/
theorem phase_block (M : ℕ) (a : ℕ → ℝ) (K₀ K₁ x h q δ : ℝ)
    (hM : 0 < M) (hq : 0 < q) (hh : 0 < h) (hd : 0 ≤ δ ∧ δ ≤ 1/2)
    (hedges : ∀ i ≤ M, ∀ j ≤ M, ∀ b c : Bool,
      |phaseEdge M a i b - phaseEdge M a j c| ≤ K₀)
    (hcrit : ∀ i ≤ M, ∀ j ≤ M, ∀ b c : Bool,
      |phasePrimitive M a (phaseTest M a i b) -
        phasePrimitive M a (phaseTest M a j c)| ≤ K₁) :
    |∑ d ∈ M.divisors, a d * latticeError x h (q*d) 0 δ| ≤
      if δ = 0 then K₀ else min K₀ (2*K₁*q/(δ*h)) := by
  apply phase_block_of_osc saw_integral M a K₀ K₁ x h q δ hM hq hh hd
  · intro u v
    exact osc_of_samples (saw_samples M a hM u) (saw_samples M a hM v) hedges
  · intro u v
    exact osc_of_samples (primitive_samples M a hM u) (primitive_samples M a hM v) hcrit

end LegendreP2.Proofs.G16
