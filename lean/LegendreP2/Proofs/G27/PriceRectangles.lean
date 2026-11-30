import LegendreP2.Skeleton.SieveRosser

/-! S7 [339,340]. The half-open grid comparison used for the local price
certificate, from G11/GridCertificate. Its proof uses only the definitions
of the skeleton and is instantiated below at the working grid widths. -/
noncomputable section
open Finset MeasureTheory Set LegendreP2.Skeleton
namespace LegendreP2.Proofs.G27.RosserPrice

/-- Layer `n` vanishes at and beyond the right edge `n + 2`. -/
theorem lossLayer_cutoff (K : ℝ) (n : ℕ) :
    ∀ s : ℝ, (n : ℝ) + 2 ≤ s → lossLayer K n s = 0 := by
  induction n with
  | zero => simp [lossLayer]
  | succ n ih =>
    intro s hs
    cases n with
    | zero => simp [lossLayer, show ¬ s < 3 by norm_num at hs; linarith]
    | succ n =>
      push_cast at hs
      have hn := Nat.cast_nonneg (α := ℝ) n
      rw [lossLayer, if_neg (fun h => by linarith [h.2])]
      have hzero : ∀ y ∈ Ici s, lossLayer K (n+1) (y-1) = 0 := by
        intro y hy
        apply ih
        change s ≤ y at hy
        push_cast
        linarith
      simp only [rosserStep, hzero s (Set.mem_Ici.mpr le_rfl), mul_zero, zero_add]
      rw [setIntegral_eq_zero_of_forall_eq_zero hzero, mul_zero]

/-- Half-open grid cell with origin `a` and width `δ`. -/
def gridCell (a δ : ℝ) (i : ℕ) : Set ℝ :=
  Ico (a + i * δ) (a + (i + 1 : ℝ) * δ)

private theorem cell_exists {a δ x : ℝ} {m : ℕ} (hd : 0 < δ)
    (hl : a ≤ x) (hr : x < a + m * δ) : ∃ i < m, x ∈ gridCell a δ i := by
  have hq : 0 ≤ (x-a)/δ := div_nonneg (sub_nonneg.mpr hl) hd.le
  let i := ⌊(x-a)/δ⌋₊
  refine ⟨i, (Nat.floor_lt hq).2 ((div_lt_iff₀ hd).2 (by linarith)), ?_, ?_⟩
  · have h := (le_div_iff₀ hd).1 (Nat.floor_le hq)
    dsimp [i]
    linarith
  · have h := (div_lt_iff₀ hd).1 (Nat.lt_floor_add_one ((x-a)/δ))
    dsimp [i]
    linarith

/-- A finite row of left-rectangle heights bounds every tail starting at or
after `a`, including a query exactly on the last cell boundary. -/
theorem integral_le_left_rectangles {f : ℝ → ℝ} {a δ s : ℝ} {m : ℕ} (A : ℕ → ℝ)
    (hd : 0 < δ) (hs : a ≤ s) (hA : ∀ i, 0 ≤ A i)
    (hcell : ∀ i < m, ∀ x ∈ gridCell a δ i, f x ≤ A i)
    (hend : ∀ x, a + m * δ ≤ x → f x ≤ 0) :
    ∫ x in Ici s, f x ≤ δ * ∑ i ∈ range m, A i := by
  classical
  let R (i : ℕ) := (gridCell a δ i).indicator (fun _ => A i)
  have hR (i : ℕ) (x : ℝ) : 0 ≤ R i x := by
    by_cases h : x ∈ gridCell a δ i <;> simp [R, h, hA]
  have hRi (i : ℕ) : Integrable (R i) := by
    apply (integrable_indicator_iff measurableSet_Ico).2
    exact integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
  have hsum := integrable_finsetSum (range m) (fun i _ => hRi i)
  have hpos (x : ℝ) := sum_nonneg (s := range m) (fun i _ => hR i x)
  have hdom (x : ℝ) (hx : x ∈ Ici s) : f x ≤ ∑ i ∈ range m, R i x := by
    by_cases h : x < a + m * δ
    · obtain ⟨i, hi, hxi⟩ := cell_exists hd (hs.trans hx) h
      have hsng := single_le_sum (f := fun j => R j x) (fun j _ => hR j x) (mem_range.2 hi)
      exact (hcell i hi x hxi).trans (by simpa only [R, indicator_of_mem hxi] using hsng)
    · exact (hend x (le_of_not_gt h)).trans (hpos x)
  have hbound : (∫ x in Ici s, f x) ≤ ∫ x, ∑ i ∈ range m, R i x := by
    by_cases hint : IntegrableOn f (Ici s)
    · exact (setIntegral_mono_on hint hsum.integrableOn measurableSet_Ici hdom).trans
        (setIntegral_le_integral hsum (Filter.Eventually.of_forall hpos))
    · rw [integral_undef hint]
      exact integral_nonneg hpos
  convert hbound using 1
  rw [integral_finsetSum _ (fun i _ => hRi i), mul_sum]
  apply sum_congr rfl
  intro i _
  have h : a + i * δ ≤ a + (i + 1 : ℝ) * δ := by linarith
  simp only [R, gridCell, integral_indicator_const _ measurableSet_Ico,
    Real.volume_real_Ico_of_le h, smul_eq_mul]
  ring

/-- A direct row update, including the atom `(K-1) A 0`. Here `q` is the
query cell's left edge and `A i` majorizes the shifted input on cell `i`.
For `q=j/g`, `δ=1/g`, the integral coefficient is `K/j`. -/
theorem rosserStep_left_rectangles {K q δ s : ℝ} {b : ℝ → ℝ} {m : ℕ} (A : ℕ → ℝ)
    (hK : 1 ≤ K) (hq : 0 < q) (hd : 0 < δ) (hs : q ≤ s) (hs' : s < q + δ)
    (hA : ∀ i, 0 ≤ A i)
    (hcell : ∀ i < m, ∀ y ∈ gridCell q δ i, b (y-1) ≤ A i)
    (hend : ∀ y, q + m * δ ≤ y → b (y-1) ≤ 0) :
    rosserStep K b s ≤ (K-1)*A 0 + (K/q) * (δ * ∑ i ∈ range m, A i) := by
  have hatom : b (s-1) ≤ A 0 := by
    cases m with
    | zero => exact (hend s (by simpa using hs)).trans (hA 0)
    | succ m => apply hcell 0 (Nat.zero_lt_succ _) s; simpa [gridCell] using And.intro hs hs'
  have htail := integral_le_left_rectangles A hd hs hA hcell hend
  have hK0 : 0 ≤ K := by linarith
  have hs0 := hq.trans_le hs
  unfold rosserStep
  apply add_le_add (mul_le_mul_of_nonneg_left hatom (sub_nonneg.mpr hK))
  exact (mul_le_mul_of_nonneg_left htail (div_nonneg hK0 hs0.le)).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hK0 hq hs)
      (mul_nonneg hd.le (sum_nonneg (fun i _ => hA i))))

/-- Column `j` has left edge `j/g`. The numerical checker uses rational
arithmetic; the same definitions specialize to the real semantic bound. -/
def gridPoint {F : Type*} [Field F] (g j : ℕ) : F := (j : F) / g

def gridDirectPrice {F : Type*} [Field F] (g n j : ℕ) (K : F) (H : ℕ → ℕ → F) : F :=
  (K-1) * H n (j-g) + K / gridPoint g j *
    ((1 / (g : F)) * ∑ i ∈ range ((n+3)*g-j), H n (j-g+i))

/-- The three checks on a finite table. `n` in `direct` is the previous
layer number. The short branch uses the already rounded column `3*g` of
the new row. All the arithmetic in these inequalities can be rational. -/
structure RosserGridChecks (F : Type*) [Field F] [LinearOrder F] (g depth : ℕ)
    (K : F) (H : ℕ → ℕ → F) : Prop where
  nonneg : ∀ n j, 0 ≤ H n j
  first : ∀ j, g ≤ j → j < 3*g → 3*K / gridPoint g j - 1 ≤ H 1 j
  direct : ∀ n, 1 ≤ n → n < depth → ∀ j,
    (if Odd (n+1) then 3*g else 2*g) ≤ j → j < (n+3)*g →
    gridDirectPrice g n j K H ≤ H (n+1) j
  short : ∀ n, 1 ≤ n → n < depth → Odd (n+1) → ∀ j, g ≤ j → j < 3*g →
    3*K / gridPoint g j * H (n+1) (3*g) ≤ H (n+1) j

private theorem gridPoint_mono {g i j : ℕ} (h : i ≤ j) :
    (gridPoint g i : ℝ) ≤ gridPoint g j :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)

private theorem gridPoint_mul (g k : ℕ) (hg : 0 < g) :
    (gridPoint g (k*g) : ℝ) = k := by
  simp [gridPoint, (by exact_mod_cast hg.ne' : (g : ℝ) ≠ 0)]

private lemma direct_grid_cell {K : ℝ} {H : ℕ → ℕ → ℝ} {g n j : ℕ}
    (hg : 0 < g) (hK : 1 ≤ K) (hjg : g ≤ j) (hjend : j ≤ (n+3)*g)
    (hA : ∀ i, 0 ≤ H n i)
    (prev : ∀ k, j-g ≤ k → ∀ u, gridPoint g k ≤ u → u < gridPoint g (k+1) →
      lossLayer K n u ≤ H n k)
    (s : ℝ) (hs : gridPoint g j ≤ s) (hs' : s < gridPoint g (j+1)) :
    rosserStep K (lossLayer K n) s ≤ gridDirectPrice g n j K H := by
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have hj' : (0 : ℝ) < j := by exact_mod_cast (hg.trans_le hjg)
  have hwidth : gridPoint g (j+1) = (gridPoint g j : ℝ) + 1/g := by
    simp [gridPoint, add_div]
  rw [hwidth] at hs'
  have hh := rosserStep_left_rectangles (b := lossLayer K n) (m := (n+3)*g-j) (fun i => H n (j-g+i)) hK
    (div_pos hj' hg') (one_div_pos.mpr hg') hs hs' (fun i => hA _)
  apply le_trans (hh ?_ ?_)
  · simp [gridDirectPrice, gridPoint]
  · intro i _ y hy
    have edge (k : ℕ) : (gridPoint g (j-g+k) : ℝ) + 1 = gridPoint g j + k*(1/(g : ℝ)) := by
      simp only [gridPoint, Nat.cast_add, Nat.cast_sub hjg]
      field_simp
      ring
    obtain ⟨hlo, hhi⟩ := hy
    apply prev (j-g+i) (by omega) (y-1)
    · change gridPoint g j + i*(1/(g : ℝ)) ≤ y at hlo
      linarith [edge i]
    · change y < gridPoint g j + (i+1 : ℝ)*(1/(g : ℝ)) at hhi
      have h := edge (i+1)
      rw [Nat.cast_add_one, ← Nat.add_assoc] at h
      linarith
  · intro y hy
    have e : (j : ℝ)/g + ((n+3)*g-j : ℕ) * (1/(g : ℝ)) = (n : ℝ) + 3 := by
      simp only [Nat.cast_sub hjend, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
      field_simp
      ring
    exact (lossLayer_cutoff K n (y-1) (by linarith)).le

private theorem gridPoint_strict {g i j : ℕ} (hg : 0 < g) (h : i < j) :
    (gridPoint g i : ℝ) < gridPoint g j :=
  (div_lt_div_iff_of_pos_right (by exact_mod_cast hg : (0 : ℝ) < g)).2 (by exact_mod_cast h)

/-- Every accepted row covers the full admissible real domain. When a query
is exactly `3`, it uses the direct column, through the strict right cell edge.
Columns beyond the support are covered by `lossLayer_cutoff`. -/
theorem rosserGrid_sound {K : ℝ} {g depth : ℕ} {H : ℕ → ℕ → ℝ}
    (hg : 0 < g) (hK : 1 ≤ K) (C : RosserGridChecks ℝ g depth K H) (n : ℕ) :
    1 ≤ n → n ≤ depth → ∀ j, (if Odd n then g else 2*g) ≤ j →
    ∀ s : ℝ, gridPoint g j ≤ s → s < gridPoint g (j+1) → lossLayer K n s ≤ H n j := by
  induction n with
  | zero => omega
  | succ n ih =>
    intro _ hdepth j hj s hs hs'
    have h3 : (gridPoint g (3*g) : ℝ) = 3 := by simpa using gridPoint_mul g 3 hg
    have hjg : g ≤ j := by split at hj <;> omega
    have hql : (0 : ℝ) < gridPoint g j := div_pos (by exact_mod_cast hg.trans_le hjg) (by exact_mod_cast hg)
    have hK3 : 0 ≤ 3*K := by linarith
    by_cases hend : (n+3)*g ≤ j
    · have hcut := (gridPoint_mono (g := g) hend).trans hs
      rw [gridPoint_mul g _ hg] at hcut
      rw [lossLayer_cutoff K _ s (by push_cast at hcut ⊢; linarith)]
      exact C.nonneg _ _
    cases n with
    | zero =>
      have hj3 : j < 3*g := by simpa using lt_of_not_ge hend
      have hquery := hs'.trans_le (gridPoint_mono (g := g) (show j+1 ≤ 3*g by omega))
      rw [h3] at hquery
      rw [lossLayer, if_pos hquery]
      exact (sub_le_sub_right (div_le_div_of_nonneg_left hK3 hql hs) _).trans (C.first j hjg hj3)
    | succ n =>
      have direct (l : ℕ) (hl : (if Odd (n+2) then 3*g else 2*g) ≤ l)
          (hlend : l < (n+1+3)*g) (x : ℝ) (hx : gridPoint g l ≤ x) (hx' : x < gridPoint g (l+1)) :
          rosserStep K (lossLayer K (n+1)) x ≤ H (n+2) l := by
        have hprev : (if Odd (n+1) then g else 2*g) ≤ l-g := by
          by_cases ho : Odd (n+2)
          · rw [if_pos ho] at hl
            split <;> omega
          · rw [if_neg ho] at hl
            have hn : Odd (n+1) := by rw [Nat.odd_iff] at *; omega
            rw [if_pos hn]
            omega
        apply (direct_grid_cell hg hK (by split at hl <;> omega) hlend.le (C.nonneg _)
          (fun k hk => ih (by omega) (by omega) k (hprev.trans hk)) x hx hx').trans
        exact C.direct (n+1) (by omega) (by omega) l hl hlend
      rw [lossLayer]
      split_ifs with hshort
      · obtain ⟨ho, hlt⟩ := hshort
        have hj3 : j < 3*g := by
          by_contra! hh
          have := (gridPoint_mono (g := g) hh).trans hs
          linarith
        have hstep := direct (3*g) (by simp [ho])
          (Nat.mul_lt_mul_of_pos_right (by omega) hg) 3 h3.le
          (h3 ▸ gridPoint_strict hg (Nat.lt_succ_self (3*g)))
        exact ((mul_le_mul_of_nonneg_left hstep (div_nonneg hK3 (hql.trans_le hs).le)).trans
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hK3 hql hs) (C.nonneg _ _))).trans
            (C.short (n+1) (by omega) (by omega) ho j hjg hj3)
      · apply direct j ?_ (lt_of_not_ge hend) s hs hs'
        by_cases ho : Odd (n+2)
        · rw [if_pos ho]
          by_contra! hh
          have he := hs'.trans_le (gridPoint_mono (g := g) (show j+1 ≤ 3*g by omega))
          rw [h3] at he
          exact hshort ⟨ho, he⟩
        · simpa only [if_neg ho] using hj

end LegendreP2.Proofs.G27.RosserPrice
